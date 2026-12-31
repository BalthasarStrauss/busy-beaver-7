(* SBC7_19276.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19276) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19276_00 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD1RE_0LE0RA_0LA1RF_0LA---_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19276_01 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD0LD_1LF1LE_---0LC_1RA1LF_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19276_02 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD0LE_1LF1LE_0RA0LC_1RG---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19276_03 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD0LG_1LF1LE_---0LC_1RA1RG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19276_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_0RD---_0RE1RB_1LE1LF_0LG0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_0LD---_0LE1LB_1RE1RF_0RG0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19276_05 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0RA_0RC1LE_0LF1LB_1RG0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19276_06 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1LG_---1LE_1LF1LF_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1RG_---1RE_1RF1RF_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19276_07 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1LG_---1LE_1RD1LF_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1RG_---1RE_1LD1RF_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19276_08 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RF_0LE1LD_1RF1LE_0RA0LF_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19276_09 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD---_1LA1LE_1RF1RA_1RD1LB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19276_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RA_0LF0RE_0RC1LD_1LB0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19276_11 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RA_0LF1LB_0RC0LE_1LB0LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19276_12 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RA_0LF1RB_0RC0LE_1LB0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19276_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD---_1LE0RC_0LF0LD_1RA1RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19276_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD---_1LE0RC_0LF0LD_1RA1RD_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.
