(* SBC7_20037.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20037) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20037_00 : ~halts (TM_from_str "1RB1RB_0RC0RA_0RD---_1RE0RG_1LF1RB_1LD0LG_0LG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_20037_01 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0LG_1LE0LF_0RA0LC_0LE0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0RG_1RE0RF_0LA0RC_0RE0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_20037_02 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0LG_1LE0LF_0RA0LC_0LE1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0RG_1RE0RF_0LA0RC_0RE1RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20037_03 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0LG_1LE0LF_0RA0LC_0LE1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0RG_1RE0RF_0LA0RC_0RE1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20037_04 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0LG_1LE0LF_0RA1LC_0LE0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0RG_1RE0RF_0LA1RC_0RE0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20037_05 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0LG_1LE0LF_0RA1LC_0LE1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0RG_1RE0RF_0LA1RC_0RE1RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20037_06 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0LG_1LE0LF_0RA1LC_0LE1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0RG_1RE0RF_0LA1RC_0RE1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20037_07 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LA_1LE0LF_0RA1LC_0LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RA_1RE0RF_0LA1RC_0RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20037_08 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LF_1LE0LG_0RC0LC_1RB---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RF_1RE0RG_0LC0RC_1LB---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_20037_09 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LG_1LE0LF_0RA0LC_0LE0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RG_1RE0RF_0LA0RC_0RE0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20037_10 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LG_1LE0LF_0RA0LC_0LE1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RG_1RE0RF_0LA0RC_0RE1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20037_11 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LG_1LE0LF_0RA1LC_0LE0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RG_1RE0RF_0LA1RC_0RE0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20037_12 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LG_1LE0LF_0RA1LC_0LE1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RG_1RE0RF_0LA1RC_0RE1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20037_13 : ~halts (TM_from_str "1RB1RB_0RC0RA_1RD0RE_1RE1RB_0LE1LF_1LC0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20037_14 : ~halts (TM_from_str "1RB1RB_0RC0RA_1RD0RF_1RE1RB_0LF---_0LC1LG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
