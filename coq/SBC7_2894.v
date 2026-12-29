(* SBC7_2894.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2894) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2894_00 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0LC_1LC1RE_0LE0RF_1RG---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0RC_1RC1LE_0RE0LF_1LG---_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_2894_01 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0LF_1LC1RE_0LE0RF_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0RF_1RC1LE_0RE0LF_0LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2894_02 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0LG_1RE0RA_1RF---_1LC0LF_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0RG_1LE0LA_1LF---_1RC0RF_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2894_03 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0LG_1RE0RA_1RF---_1LC0LF_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0RG_1LE0LA_1LF---_1RC0RF_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_2894_04 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RA_0RG0LE_1LF1LF_0LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LA_0LG0RE_1RF1RF_0RA0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_2894_05 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RF_0LE0LC_0RA0LC_1RG1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_2894_06 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA1RD_1RF0LE_1LD1LA_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2894_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE0RF_1LA0LE_1RG1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE0LF_1RA0RE_1LG1RB_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2894_08 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE0RG_1LA0LF_1LA---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE0LG_1RA0RF_1RA---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2894_09 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE1RF_1LA0LE_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE1LF_1RA0RE_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2894_10 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE1RF_1LA0LE_0LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE1LF_1RA0RE_0RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2894_11 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE1RF_1LA0LE_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE1LF_1RA0RE_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2894_12 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE1RF_1LA0LE_0LF1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE1LF_1RA0RE_0RF1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2894_13 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE1RG_1LA0LF_1LA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE1LG_1RA0RF_1RA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2894_14 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LC0RA_1LE1RG_1LA0LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1RC0LA_1RE1LG_1RA0RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
