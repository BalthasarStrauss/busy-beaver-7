(* SBC7_17967.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17967) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_17967_00 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD---_1LE1RF_1LA0LE_0LF0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD---_1RE1LF_1RA0RE_0RF0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_17967_01 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD---_1LE1RF_1LA0LE_0LF0RG_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD---_1RE1LF_1RA0RE_0RF0LG_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_17967_02 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD---_1LE1RF_1LA0LE_1LF0RG_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD---_1RE1LF_1RA0RE_1RF0LG_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RD_0LE0LF_1RB1LC_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LD_0RE0RF_1LB1RC_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RD_0LE0LF_1RB1LC_0RE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LD_0RE0RF_1LB1RC_0LE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RD_0LE0LG_0RF1LC_0LA1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LD_0RE0RG_0LF1RC_0RA1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17967_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RC_1LE0RA_1LA0LF_1LA---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1LC_1RE0LA_1RA0RF_1RA---_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RD_0LE0LF_1RB1LC_0RA---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LD_0RE0RF_1LB1RC_0LA---_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_08 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RD_0LE0LF_1RB1LC_0RE---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LD_0RE0RF_1LB1RC_0LE---_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RD_0LE0LG_0RF1LC_0LA---_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LD_0RE0RG_0LF1RC_0RA---_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_17967_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0LE_1RE0RG_0LF---_1LA1LF_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD0RE_1LE0LG_0RF---_1RA1RF_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17967_11 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_0RG0LE_1RF0LB_0RG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_12 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD0LG_0LE1RF_0RF1LC_0LA1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1RD0RG_0RE1LF_0LF1RC_0RA1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_13 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RD_0LE0LF_1RB1LC_0RA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LD_0RE0RF_1LB1RC_0LA1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17967_14 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RD_0LE0LF_1RB1LC_0RE1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LD_0RE0RF_1LB1RC_0LE1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
