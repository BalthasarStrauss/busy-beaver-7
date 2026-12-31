(* SBC7_13681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13681_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1RF_1RF1RG_1LA0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13681_01 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD0RF_1LA1RD_1RC---_1RC1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13681_02 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RA_0RE0LB_1LF0LG_0LA1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13681_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RA_0RE1LF_1LF0LG_0LA1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13681_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RA_0RE1LF_1LF0RC_0LA0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13681_05 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RF_1LA1RD_1RF---_0RA0RG_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13681_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RF_1LA1RD_1RF---_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_13681_07 : ~halts (TM_from_str "1RB0LD_0RC1RE_0RD0RA_1LE0LF_1LC0LG_1LB---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_0LD0LA_1RE0RF_1RC0RG_1RB---_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_13681_08 : ~halts (TM_from_str "1RB0LD_0RC1RE_0RD0RA_1LE1RB_0LF---_0LG0LC_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_0LD0LA_1RE1LB_0RF---_0RG0RC_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13681_09 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC0LA_1LE1RC_1LA1LF_0LG0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RC0RA_1RE1LC_1RA1RF_0RG0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13681_10 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC0LA_1LE1RC_1LA1LF_1RB0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RC0RA_1RE1LC_1RA1RF_1LB0LG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13681_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC1RD_0RG0LE_0LC0RF_0LA---_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_13681_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC1RD_0RG0LE_0RG0RF_0LA---_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13681_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA1LD_1RF1RG_0RA0RE_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13681_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA1LD_1RF1RG_1LA0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
