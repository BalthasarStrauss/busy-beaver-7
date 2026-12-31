(* SBC7_19572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19572_00 : ~halts (TM_from_str "1RB1LD_0RC0RF_0RD0RB_1LE0RG_0LF---_0LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_0LD0LB_1RE0LG_0RF---_0RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19572_01 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA1LG_0RF1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA1RG_0LF1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19572_02 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA1LG_0RG---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA1RG_0LG---_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19572_03 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA1LG_1LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA1RG_1RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19572_04 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LE0LA_1LA0LF_0RE0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_1RE0RA_1RA0RF_0LE0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19572_05 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LE0LA_1LA1LF_1RB0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_1RE0RA_1RA1RF_1LB0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19572_06 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RE_0LA0LD_1LA0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19572_07 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA0RB_0RD0LA_0LF1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19572_08 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA0RB_0RD1RG_0LG---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19572_09 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1LB_1RD1RG_0RD0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19572_10 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1RE_1RB0LA_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19572_11 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA1RE_1RF0LA_0RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19572_12 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LE0RB_1RF0LF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_19572_13 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RG_0LE0LA_1LC0LF_1RC---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19572_14 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0LC_0LE0RA_1LA0LE_0RG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD0RC_0RE0LA_1RA0RE_0LG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
