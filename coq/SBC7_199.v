(* SBC7_199.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 199) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_199_00 : ~halts (TM_from_str "1RB---_0LC0RE_0RE0LD_1LE1LE_1RF0LB_1LC0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LE0RD_1RE1RE_1LF0RB_1RC0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_199_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RE1RD_0RE0RA_1RF0LG_1RG1RA_1LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_199_02 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_1LE1LF_0RD0LB_1RG0RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LF0RD_1RE1RF_0LD0RB_1LG0LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_199_03 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_1LE1LF_0RD0LB_1RG1RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LF0RD_1RE1RF_0LD0RB_1LG1LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_199_04 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_1LE1RC_1RC0LB_1RG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LF0RD_1RE1LC_1LC0RB_1LG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_199_05 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_1LE1RC_1RC0LB_1RG0RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LF0RD_1RE1LC_1LC0RB_1LG0LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_199_06 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_1LE1RC_1RC0LB_1RG0RA_1LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LF0RD_1RE1LC_1LC0RB_1LG0LA_1RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_199_07 : ~halts (TM_from_str "1RB---_0LC0RE_0RF1RD_1LD0LE_1RF1LG_1RB0RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_199_08 : ~halts (TM_from_str "1RB---_0LC0RE_0RG0LD_1LE1LE_1RF0LB_1LC0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LG0RD_1RE1RE_1LF0RB_1RC0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_199_09 : ~halts (TM_from_str "1RB---_0LC0RE_0RG0LD_1LE1LG_1RF0LB_1LC0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LG0RD_1RE1RG_1LF0RB_1RC0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_199_10 : ~halts (TM_from_str "1RB---_0LC0RE_0RG1RD_1LE1RC_1RG0LF_1LE0LD_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_199_11 : ~halts (TM_from_str "1RB---_0LC0RE_1LB0RD_1LE1LA_1RF0LD_1LG0RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB0LD_1RE1RA_1LF0RD_1RG0LE_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_199_12 : ~halts (TM_from_str "1RB---_0LC0RE_1LB0RD_1LE1LA_1RF0LD_1LG1LC_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB0LD_1RE1RA_1LF0RD_1RG1RC_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_199_13 : ~halts (TM_from_str "1RB---_0LC0RE_1LB1RD_0RB0RA_1RC1RF_1LG0LE_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_199_14 : ~halts (TM_from_str "1RB---_0LC0RE_1LB1RD_1LE1LA_1RF0LD_1LG0RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB1LD_1RE1RA_1LF0RD_1RG0LE_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
