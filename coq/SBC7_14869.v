(* SBC7_14869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14869_00 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LA1RF_0LF---_0LB1LB_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14869_01 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LA1RF_0LF0RB_0LB1LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14869_02 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LA1RG_1LF0RD_0LB---_0LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14869_03 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14869_04 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14869_05 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RE_0LE1RA_1RF0LB_0LF1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14869_06 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC0LB_0RD0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14869_07 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC1RC_0RD0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14869_08 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC1RC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14869_09 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_0LA0RB_0LC1RD_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14869_10 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_1LA0LD_0RB0LE_1LB---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14869_11 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RF_1LA0LD_0RB0RC_1LB---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14869_12 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1LA_1RE0LF_1RF0RA_1LD0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14869_13 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1RA_1LE0LC_0LF0LE_1LB1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD1LA_1RE0RC_0RF0RE_1RB1RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;1;1;0;0] [1;1;1;0;0] [0;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14869_14 : ~halts (TM_from_str "1RB0RE_0RC1LA_0LD0RF_1LE1RA_1RC0LD_1RG---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
