(* SBC7_3554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3554_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LE0RD_1RF0LB_1LA0LA_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3554_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LE0RD_1RF0LB_1LA0LG_0RB0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3554_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA0LD_1RE0LF_1RB0RG_1LD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3554_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA0LD_1RE0LG_0LE1RF_1RB---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3554_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_1RF1RE_1LA1RC_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3554_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_1RF1RE_1LA1RC_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3554_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RB1LC_1LE1RD_0LF1RB_---1LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LB1RC_1RE1LD_0RF1LB_---1RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3554_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RD1LB_1LE1RC_0LF1RG_1RC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LD1RB_1RE1LC_0RF1LG_1LC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_3554_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RD1LB_1RF1RA_0LF0RA_1LG---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LD1RB_1LF1LA_0RF0LA_1RG---_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3554_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RE1LA_---0RB_0LA1RF_0RE0RG_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3554_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RF1LD_1LE0RF_0LC1RG_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LF1RD_1RE0LF_0RC1LG_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=- *)
Lemma sbc7_3554_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LB_---0RE_1LB1RF_0LG0RG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RB_---0LE_1RB1LF_0RG0LG_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011011 d1=111011 d1a=11 *)
Lemma sbc7_3554_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LB_---0RE_1LB1RF_0LG0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RB_---0LE_1RB1LF_0RG0LG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3554_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RE0LG_1LD0LF_1RA0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LE0RG_1RD0RF_1LA0LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3554_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RE1LG_1LD0LF_1RA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LE1RG_1RD0RF_1LA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
