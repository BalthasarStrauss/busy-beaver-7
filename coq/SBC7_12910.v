(* SBC7_12910.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12910) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12910_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LA1LD_0LE1LF_1RF0LC_0LB0LE_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RA1RD_0RE1RF_1LF0RC_0RB0RE_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12910_01 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LG_0LE0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RG_0RE0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12910_02 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RD_1RA0LE_0LF0LF_0RB1RF_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12910_03 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1RD_1RA0LE_1RB0LF_0RB1RF_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_12910_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0LD_1RC1RE_0LG1LF_1LD0LC_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RE0RD_1LC1LE_0RG1RF_1RD0RC_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D G [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12910_05 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1RD_0RB0LE_1LB0LC_1LA1LB_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RF1LD_0LB0RE_1RB0RC_1RA1RB_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12910_06 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LF_0LC0LE_1LA0RC_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RF_0RC0RE_1RA0LC_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12910_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0RD_1LB1LE_0LF1LG_1LD0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA0LD_1RB1RE_0RF1RG_1RD0RF_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12910_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LD_1RE1RF_0RA0RD_0RB0LF_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12910_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0RB0LD_1RF1RD_0RD0RE_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12910_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_1LD0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12910_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LG0RD_1LB1LE_0LF1LA_1LD0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RG0LD_1RB1RE_0RF1RA_1RD0RF_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12910_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0LD_1RE0LD_0LF0RA_1RC1LD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12910_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_0LE0RA_1RA0LF_0RB1RB_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12910_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LD_0LB0RE_0LF1LE_0RA0LC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RD_0RB0LE_0RF1RE_0LA0RC_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
