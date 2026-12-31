(* SBC7_12596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12596_00 : ~halts (TM_from_str "1RB0LD_0LC1RB_1LF1RD_0RE0LB_1RC0RE_---0LG_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12596_01 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LF1RD_0RE0LB_1RC0RE_---0LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12596_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RE_0LE0LB_0RG1LF_0LE1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_12596_03 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD0LA_1RE1LB_1LE1LF_1LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD0RA_1LE1RB_1RE1RF_1RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12596_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_1RE0LG_1LE0LA_0RC---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12596_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_1RE1LF_1LE0RD_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12596_06 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LA0RF_0LG---_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12596_07 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LA1RF_0LG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12596_08 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LF0RG_1RB---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12596_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LC0LA_0RE1RC_1LF0RB_0LG---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RC0RA_0LE1LC_1RF0LB_0RG---_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12596_10 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD1RA_0RE1LD_1LF1LG_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12596_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RE_0LE0RA_0RF0LB_0LA0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12596_12 : ~halts (TM_from_str "1RB0LD_1LC---_1LA1RD_1RF0RE_0LC1LF_1LD1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12596_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RA1LD_1LE0RF_1LA0LG_1RB1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0LA1RD_1RE0LF_1RA0RG_1LB1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12596_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LE_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RE_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
