(* SBC7_12587.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12587) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12587_00 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_1RC1RE_1LF0RC_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12587_01 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB1RF_1LB0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB1LF_1RB0LA_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12587_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LA1LE_1LF1LF_0LC0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_1RA1RE_1RF1RF_0RC0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_03 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LE_1LE1LA_0LF0RE_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RE_1RE1RA_0RF0LE_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12587_04 : ~halts (TM_from_str "1RB---_1RC1RF_0LC0RD_1RE1LF_0LB0RA_0LG0RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RC0LD_1LE1RF_0RB0LA_0RG0LF_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12587_05 : ~halts (TM_from_str "1RB---_1RC1RG_0LC0RD_1RE1LG_0LF0RA_1LD0LF_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RC0LD_1LE1RG_0RF0LA_1RD0RF_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_06 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RF_1LA0RE_1RC1RG_0RD0LG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_07 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF1RD_1LD0LE_0RB1RG_0RG---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_08 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_0RF---_0LG0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_1RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_10 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LF_0RC1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_11 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA1LF_1RD---_0RC0RG_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_12 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_1LB---_1RG0RD_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_13 : ~halts (TM_from_str "1RB0LA_1LC---_1RA1LD_0RE1RA_0RG0LF_1RE0RD_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12587_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RC0LD_1RE1RF_0RF---_0LA1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
