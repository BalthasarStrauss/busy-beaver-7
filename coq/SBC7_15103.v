(* SBC7_15103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15103_00 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15103_01 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RE0RD_0LE---_1LA0RG_1LE1RC_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15103_02 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RE1RD_1LE---_1LA0LE_1RA0LD_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_15103_03 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15103_04 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_15103_05 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LA1LD_0LE---_1LB0RC_0RE0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1RA1RD_0RE---_1RB0LC_0LE0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_15103_06 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LA1LD_1RC0LE_1LB0RC_0RE0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1RA1RD_1LC0RE_1RB0LC_0LE0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15103_07 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LA1RD_1LE0RG_0RC0LC_1LE---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15103_08 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD0RC_0LE1RF_1LF0LC_1RA1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15103_09 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1RC_1RA1LE_0RF0LG_0RB0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15103_10 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1RC_1RA1LE_0RF1RB_0RB0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15103_11 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1RC_1RA1LE_0RF1RB_1LD0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15103_12 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LF1RD_1LE1RC_0RC0LF_1RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15103_13 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RA1LD_1RE0LF_---0RC_0LA0RD_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LA1RD_1LE0RF_---0LC_0RA0LD_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15103_14 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RA1LD_1RE0LF_---0RC_0LA0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LA1RD_1LE0RF_---0LC_0RA0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
