(* SBC7_13696.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13696) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13696_00 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LA_0LE1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RA_0RE1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13696_01 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13696_02 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE0LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13696_03 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13696_04 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_13696_05 : ~halts (TM_from_str "1RB0LD_1LC0LA_0RD0LB_1RB1RE_0RF---_1RG1RF_0LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1;0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_13696_06 : ~halts (TM_from_str "1RB0LD_1LC0LA_0RD0LB_1RB1RE_0RF---_1RG1RF_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1;0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13696_07 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LD1RC_0LE1LA_1LF0RG_1RE---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RD1LC_0RE1RA_1RF0LG_1LE---_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13696_08 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LE1RB_1LB---_1LF0RG_1RG0LD_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RE1LB_1RB---_1RF0LG_1LG0RD_1LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13696_09 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LF1RA_1RF0LE_1LB---_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RF1LA_1LF0RE_1RB---_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E A [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13696_10 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LG0RD_0LF1LE_0RC---_1RE1LC_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RG0LD_0RF1RE_0LC---_1LE1RC_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13696_11 : ~halts (TM_from_str "1RB0LD_1LC0LA_1RF1RD_0LB0LE_0RG0RF_1LB1RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13696_12 : ~halts (TM_from_str "1RB0LD_1LC0LC_0LA1RA_1LB0RE_1RF0RG_1LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_0RA1LA_1RB0LE_1LF0LG_1RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13696_13 : ~halts (TM_from_str "1RB0LD_1LC0LD_1LA0RA_0LE0RF_1RF0LF_0RG0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13696_14 : ~halts (TM_from_str "1RB0LD_1LC0LD_1LA0RA_0LE0RF_1RF0LF_0RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
