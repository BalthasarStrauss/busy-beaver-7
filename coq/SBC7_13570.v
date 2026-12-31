(* SBC7_13570.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13570) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13570_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_0RB1RE_1LF1RG_1RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13570_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_0RF1RE_1LF1RG_1RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13570_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_1RC1RE_1LF---_1LB0LF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13570_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_1RE1RE_1LF---_1LB0LF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13570_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_1RF0RE_1LC0LG_0LF1LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD0LA_1LF0LE_1RC0RG_0RF1RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13570_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RD_0RE1RD_1LF1RB_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13570_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RD_1LA0RE_1LF0RE_0LC---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13570_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RD_1LA0RE_1LF1LB_0LC---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13570_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RD_1LA1RE_0LF0LB_---1RD_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13570_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RD_1LA1RE_0LF0RD_---1RD_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13570_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RD_1LA1RE_0RF---_0LF1RD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13570_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RD_1LA1RE_1LF1LC_---0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13570_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RF_1RF1RE_1LF---_0RA1LF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_13570_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LG_1LA1LE_0RB0LF_0LC---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RG_1RA1RE_0LB0RF_0RC---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_13570_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LG_1LA1LE_0RB0LF_1LG---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RG_1RA1RE_0LB0RF_1RG---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
