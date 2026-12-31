(* SBC7_15598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15598_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LG_0RE0LF_1LB1RB_1RA0LA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB1RG_0LE0RF_1RB1LB_1LA0RA_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_15598_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LF_0RE1LA_0RF1RB_1LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RF_0LE1RA_0LF1LB_1RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_15598_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LF_1RE1LA_0RF0LG_1LC0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RF_1LE1RA_0LF0RG_1RC0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_15598_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LF_1RE1LA_0RF0LG_1LE1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RF_1LE1RA_0LF0RG_1RE1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LD_1LE0RE_0LC0RF_0LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB1RD_1RE0LE_0RC0LF_0RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RC0LB_1RE1RG_1RB0RF_0RB0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15598_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD---_1LF0LE_0RA1RF_1RD1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0LD---_1RF0RE_0LA1LF_1LD1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD0LD_1LG1RE_0RF1LF_1LA0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD0LE_1RG1RE_0RF0LC_1LB0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD0LE_1RG1RE_0RF0LE_1LB0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1LB_1RG1RE_0RF0LC_1LB0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1LB_1RG1RE_0RF0LE_1LB0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1LG_1RG1RE_0RF0LE_1LB0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15598_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RF_1LF1RE_0RG0LC_0LE---_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_15598_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RG_1RE0LB_1RF0RC_1RA0LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.
