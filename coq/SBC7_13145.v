(* SBC7_13145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF0LD_0RD0RF_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_01 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0RG0RE_1RF1RD_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=00 d1a=01 *)
Lemma sbc7_13145_02 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1RC0LG_0LF0RF_0LA1RD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1LC0RG_0RF0LF_0RA1LD_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G B [1] [0] [1] [0] [1;0] [0;0] [1;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13145_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0RE1RB_0RF0LB_1LD0RA_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0RE1RB_0RF0LE_0LB0RA_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_05 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RG_0LC0LE_0RD0LG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LG_0RC0RE_0LD0RG_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_06 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LA_0RA1LE_0LF0LA_1LG0LC_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RD1RA_0LA1RE_0RF0RA_1RG0RC_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_07 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1RB0LC_0RF1LG_1LE1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RE1RD_1LB0RC_0LF1RG_1RE1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13145_08 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE1LC_1RB1RD_1RA1RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LD0RC_1RE1LF_0RB0LG_0LE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13145_10 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LD_0RE1RB_0RF0LC_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13145_11 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LE0RA_0RF0LD_1RG1LC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_12 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1RC0RG_0RD0LF_1RG0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_13 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE0LD_1RF1LG_0RB0LA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE0RD_1LF1RG_0LB0RA_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13145_14 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE0LD_1RF1LG_0RB0LA_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE0RD_1LF1RG_0LB0RA_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
