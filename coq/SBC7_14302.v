(* SBC7_14302.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14302) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14302_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0RD_1RE1RE_1RF0RC_0LA1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14302_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0RD_1RG1RE_1LA0RC_0LA1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F C E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_14302_02 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0RG_0RB1RE_1LA0RE_1RC0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [0] [0;1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14302_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RG0RE_1LB---_0RA1LG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14302_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RG0RE_1LB---_0RA1LG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14302_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RG1RE_0RC---_0LB1LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G D A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14302_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RG1RE_1LA---_0RA1LG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14302_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14302_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14302_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14302_10 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_14302_11 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14302_12 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14302_13 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_0LE0LE_1LA0RA_1LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_0RE0RE_1RA0LA_1RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14302_14 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LB0LE_1LA0RA_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RB0RE_1RA0LA_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.
