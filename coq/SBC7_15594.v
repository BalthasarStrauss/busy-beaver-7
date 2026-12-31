(* SBC7_15594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_15594_00 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD1LE_0LB0LF_---0RF_1RG0LA_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_0RD1RE_0RB0RF_---0LF_1LG0RA_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [0;1;1] [0] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_01 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD0LA_1LE0RG_0LF1RA_1RC---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD0RA_1RE0LG_0RF1LA_1LC---_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_02 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD0LA_1LE0RG_1LF1RA_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD0RA_1RE0LG_1RF1LA_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15594_03 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD0RF_0RE0LD_0LB0LF_1RD1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD0LF_0LE0RD_0RB0RF_1LD1LG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15594_04 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD1RG_0LB---_0LB1LF_0RC0RE_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD1LG_0RB---_0RB1RF_0LC0LE_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_05 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0LG_0LE0RE_1RF---_1RC1RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD0RG_0RE0LE_1LF---_1LC1LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15594_06 : ~halts (TM_from_str "1RB1LC_1LA0LF_0RD---_1LB0RE_0RG0LD_0LD1RE_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_07 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1LF1RD_0RE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1RF1LD_0LE1LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15594_08 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_09 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_10 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_11 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_12 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_13 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15594_14 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
