(* SBC7_15389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15389_00 : ~halts (TM_from_str "1RB1LC_0LA0RG_0RD1RF_0RE0LD_0LF0RG_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15389_01 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD0LD_1RE1RB_0RC1RF_0RA0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15389_02 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD0LG_1RE0LA_0RF0RE_1LB1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_1RD0RG_1LE0RA_0LF0LE_1RB1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15389_03 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD0LG_1RE0LA_1LD0RF_1RE0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_1RD0RG_1LE0RA_1RD0LF_1LE0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15389_04 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD0LG_1RE0LA_1LD0RF_1RE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_1RD0RG_1LE0RA_1RD0LF_1LE0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15389_05 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD0LG_1RE0LA_1RF0RE_1LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_1RD0RG_1LE0RA_1LF0LE_1RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15389_06 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD0LG_1RE0RF_1LD0RD_1RE1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_1RD0RG_1LE0LF_1RD0LD_1LE1RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15389_07 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15389_08 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LB_1RF0RE_0RD0LA_0LB0RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15389_09 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LB_1RF0RE_0RD0LF_1LC0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15389_10 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LE_0RA1RA_---0LF_0RA1LF_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15389_11 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LE_1RF1RA_---0LF_0RA1LF_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15389_12 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LF_1RA1LE_0RC1RE_1LB0RE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_15389_13 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD0LB_0RE0LE_1RF---_1RG0RD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD0RB_0LE0RE_1LF---_1LG0LD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15389_14 : ~halts (TM_from_str "1RB1LC_0LA1LB_0RD---_1LG0RE_0LF0RB_1RC1LD_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RB_0LD---_1RG0LE_0RF0LB_1LC1RD_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
