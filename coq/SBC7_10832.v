(* SBC7_10832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10832_00 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_1LG0LB_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_1RG0RB_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10832_01 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_1RC0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_1LC0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10832_02 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_1RC0LG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_1LC0RG_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_10832_03 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0LD_0RE0RG_0LC1RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0RD_0LE0LG_0RC1LA_0RG1RF_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_10832_04 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LE_0LF0LG_1LD1LF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RE_0RF0RG_1RD1RF_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10832_05 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LA0RA_1LD1LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RA0LA_1RD1RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_10832_06 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LA0RA_1LD1LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RA0LA_1RD1RF_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10832_07 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LA0RA_1LD1LF_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RA0LA_1RD1RF_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_10832_08 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_1LF0RA_1LD1LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_1RF0LA_1RD1RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10832_09 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_1LF0RA_1LD1LF_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_1RF0LA_1RD1RF_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10832_10 : ~halts (TM_from_str "1RB1RC_0LC---_1LF1RD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10832_11 : ~halts (TM_from_str "1RB1RC_0LC---_1LF1RD_0RE0LE_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10832_12 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0LD_0LE0RE_1RF1LB_0RG1LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RG0RD_0RE0LE_1LF1RB_0LG1RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10832_13 : ~halts (TM_from_str "1RB1RC_0LC---_1RD0LD_0RE0LF_1LB1LF_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10832_14 : ~halts (TM_from_str "1RB1RC_0LC---_1RD0LD_0RE1LB_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
