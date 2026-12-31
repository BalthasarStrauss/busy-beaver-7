(* SBC7_19064.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19064) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_19064_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RB_1RE1RA_0LF0RB_0LB0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19064_01 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RA_1RE0LG_1RF0RB_0LD---_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19064_02 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RA_1RE0LG_1RF0RB_0LG---_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19064_03 : ~halts (TM_from_str "1RB0RE_1RC1LA_1RD0RG_1LE0RB_0RF0LE_0LD1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1101 *)
Lemma sbc7_19064_04 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LB0RD_0LE1LC_0RF0RG_1RA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_19064_05 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LB0RD_1LE1RA_0RF0LD_0LD1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1101 *)
Lemma sbc7_19064_06 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LB0RD_1RA1LC_0RF0RG_1RA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1101 *)
Lemma sbc7_19064_07 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LB0RD_1RA1LC_1RF0RF_0LC1LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19064_08 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD0RB_1LE0LD_0LA0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RB_1RD0LB_1RE0RD_0RA0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19064_09 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LD0RA_1RE0LE_0RG1RF_0LB---_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19064_10 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RB_0RF0RA_1LA0LD_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LB_0LF0LA_1RA0RD_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19064_11 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB---_0LG0RA_0RF1RC_1LD1RG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1101 *)
Lemma sbc7_19064_12 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB---_1RF1LE_0RF0LB_1RA0RG_0LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19064_13 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1LA_1RE0LA_0LD1RF_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19064_14 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1LA_1RE0LD_0LA1RF_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
