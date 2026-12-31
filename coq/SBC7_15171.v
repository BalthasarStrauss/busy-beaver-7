(* SBC7_15171.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15171) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15171_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD0RE_0RF1LA_---0LG_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [0] [1] [0] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15171_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_1RF0RA_---0LA_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15171_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LE1RD_1RB0RE_1RC0LF_1LE1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15171_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF0LD_0RE1RB_0LB---_1RF1RA_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15171_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF1RD_1RE0LC_1LD0LF_1LE1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF1LD_1LE0RC_1RD0RF_1RE1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_15171_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE1LD_0LE---_1LF0LC_1LA0LF_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE1RD_0RE---_1RF0RC_1RA0RF_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15171_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0LD_1LE0RB_0LC0LE_1LA0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF0RD_1RE0LB_0RC0RE_1RA0LF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15171_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0LD_1LE0RC_0LC0LE_1LA0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF0RD_1RE0LC_0RC0RE_1RA0LF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15171_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15171_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15171_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15171_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA1LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15171_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF1LD_0LE---_1RC1LB_1RG0LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF1RD_0RE---_1LC1RB_1LG0RD_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15171_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0RD_1LB1LE_0LF---_1LD0LF_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0LD_1RB1RE_0RF---_1RD0RF_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_15171_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_0LE---_1LF1LC_1LA0LF_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_0RE---_1RF1RC_1RA0RF_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.
