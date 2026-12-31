(* SBC7_19286.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19286) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19286_00 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_1RB0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_1LB0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19286_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_1RB0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_1LB0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19286_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_1RB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_1LB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19286_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RF_1LE---_1LF0LD_0RA0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LF_1RE---_1RF0RD_0LA0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19286_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_0RE0LE_1LF---_0LE1RA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19286_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0LF_1LE1LD_0RA0LC_1LG0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0RF_1RE1RD_0LA0RC_1RG0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19286_06 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LD0RF_---1LE_1RA0LD_1RE1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19286_07 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LD0RF_---1LE_1RA0LD_1RE1RG_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19286_08 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LD1LF_---1LE_1RA0LD_1RE1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19286_09 : ~halts (TM_from_str "1RB1LA_0LC0LD_0RD0RD_1RE0RF_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RD_0LD0LD_1LE0LF_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19286_10 : ~halts (TM_from_str "1RB1LA_0LC0LD_1RA0RD_1RE0RF_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RD_1LA0LD_1LE0LF_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19286_11 : ~halts (TM_from_str "1RB1LA_0LC0LE_0RG1RD_1LB---_0LF1RC_1LG0RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RE_0LG1LD_1RB---_0RF1LC_1RG0LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19286_12 : ~halts (TM_from_str "1RB1LA_0LC0LF_0LE1LD_1LE---_1RF1LB_0RA0RG_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_0RE1RD_1RE---_1LF1RB_0LA0LG_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19286_13 : ~halts (TM_from_str "1RB1LA_0LC0LF_0LG0RD_1RE---_1LA0RF_0LA1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_0RG0LD_1LE---_1RA0LF_0RA1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19286_14 : ~halts (TM_from_str "1RB1LA_0LC0LF_0LG0RD_1RE0RE_1LA0RD_0LA1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_0RG0LD_1LE0LE_1RA0LD_0RA1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
