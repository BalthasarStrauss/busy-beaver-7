(* SBC7_15356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15356_00 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LG1RD_0RE1LE_1LA0RF_1RC0LC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15356_01 : ~halts (TM_from_str "1RB1LB_1LB1RC_1LF1RD_0RE1LE_1LA0RG_---0LD_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15356_02 : ~halts (TM_from_str "1RB1LB_1LC---_0LD0RA_1RD1RE_0RG0RF_1RE0RD_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_15356_03 : ~halts (TM_from_str "1RB1LB_1LC---_1LF1RD_0LA0RE_0RC0RG_0LD0LF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RF1LD_0RA0LE_0LC0LG_0RD0RF_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F B [1] [0] [0;0;1] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15356_04 : ~halts (TM_from_str "1RB1LB_1LC---_1RE1LD_1RE0LF_1LA0RC_1LC1LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1LE1RD_1LE0RF_1RA0LC_1RC1RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15356_05 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_1LC1RF_0RG1RE_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15356_06 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15356_07 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15356_08 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15356_09 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG1LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15356_10 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RG0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15356_11 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RG0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15356_12 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RG1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15356_13 : ~halts (TM_from_str "1RB1LB_1LC0LB_1RD1RA_1RE0RD_1LB0RF_1RG---_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15356_14 : ~halts (TM_from_str "1RB1LB_1LC0LC_0LF0RD_1LF1RE_0RD1RF_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RC_0RF0LD_1RF1LE_0LD1LF_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
