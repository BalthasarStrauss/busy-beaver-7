(* SBC7_10022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_10022_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RD0LB_1LF1LE_1LD---_1RB0LB_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LD0RB_1RF1RE_1RD---_1LB0RB_0LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10022_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RD1LC_1LA1RE_0RF0RB_1RA0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10022_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RD1LC_1LF1RE_1RF0LA_0LB1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10022_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RE1LD_1LE1LC_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LE1RD_1RE1RC_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_10022_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA0LD_1LE---_1LF1LE_0LB0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RA0RD_1RE---_1RF1RE_0RB0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10022_05 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LC0LD_1LE0RG_0RA0LC_0LG---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RC0RD_1RE0LG_0LA0RC_0RG---_1LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10022_06 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LC_---0RF_1RB0RE_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10022_07 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LC_---0RF_1RB0RE_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10022_08 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LC_---0RF_1RB0RE_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10022_09 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_0LB0RD_1RA---_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10022_10 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_0LB1LC_1RA---_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10022_11 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_0RB---_1RA0LB_0LC1RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE0RD_0LB---_1LA0RB_0RC1LB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10022_12 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0RD_0RB0RB_0RA0LB_1LA---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10022_13 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE1LD_1LE---_0RF0LB_0LD1LG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE1RD_1RE---_0LF0RB_0RD1RG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10022_14 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE1LD_1LE---_1RF0LB_0LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE1RD_1RE---_1LF0RB_0RD0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
