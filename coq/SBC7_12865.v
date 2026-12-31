(* SBC7_12865.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12865) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_00 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RE_1LA0RG_1RF0RD_0LD---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0RF_1LA1LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_---0RD_0LG1LC_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_03 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE0LF_0LA1RC_---0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_04 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RF_0RE1LG_0LA1RC_0LA0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_05 : ~halts (TM_from_str "1RB0LA_1LB0RC_1LE0LD_1LA0RC_0RE1RF_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12865_06 : ~halts (TM_from_str "1RB0LA_1LB1LC_1LD0RD_1LE1RA_1LF0RG_0RE---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_1RD0LD_1RE1LA_1RF0LG_0LE---_0LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_07 : ~halts (TM_from_str "1RB0LA_1LC---_0RE0LD_1RE1RF_0RF0LG_0LA1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_08 : ~halts (TM_from_str "1RB0LA_1LC---_1RA0LD_1RE0RB_0RF1LG_1RC1RD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12865_09 : ~halts (TM_from_str "1RB0LA_1LC---_1RE0LD_1RC1LG_0LD1RF_0RG1RB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_10 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RF0LD_1RA0LA_1RC0RE_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_11 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RE_0RF0LG_---1LA_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LE_0LF0RG_---1RA_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_0LD1RE_0RF0RG_0LA0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LA0LD_1RE0RB_0RF0RF_1RG1RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12865_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LA0LD_1RE0RB_0RF0RF_1RG1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
