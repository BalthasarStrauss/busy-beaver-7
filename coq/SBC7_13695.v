(* SBC7_13695.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13695) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13695_00 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RA_0LC1LC_0RF1LA_0RG0RE_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13695_01 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RA_0RF1LC_0RG1LA_0LC0RE_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13695_02 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RA_0RF1LC_0RG1LA_0LC0RE_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13695_03 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RA_0RG1LE_0LF0RG_0RG0LB_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LE1LA_0LG1RE_0RF0LG_0LG0RB_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13695_04 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_0LE0RC_0RC0LB_1LE1RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LF0RD_0RE0LC_0LC0RB_1RE1LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13695_05 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_0LE0RD_0RC0LB_1LE1RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LF0RD_0RE0LD_0LC0RB_1RE1LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13695_06 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_0RE1LB_1RC0RF_0RA1LG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13695_07 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_1RE1LE_0RF0LB_1LF1RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13695_08 : ~halts (TM_from_str "1RB0LD_1LC---_1RF1LD_1LE0RG_0LC0LF_0RD1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LF1RD_1RE0LG_0RC0RF_0LD1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13695_09 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB---_0LG1LE_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB---_0RG1RE_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13695_10 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LA_0LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RA_0RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13695_11 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LA_0LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RA_0RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13695_12 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LA_0LE0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RA_0RE0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13695_13 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LA_0LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RA_0RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13695_14 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LD0RC_1RE1LF_0RB1LA_0LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RD0LC_1LE1RF_0LB1RA_0RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
