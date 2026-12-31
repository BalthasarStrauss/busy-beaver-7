(* SBC7_12611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12611_00 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB0LF_0RE1RB_0LC---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12611_01 : ~halts (TM_from_str "1RB0RE_0LB1LC_1RD0LF_---1RE_1LF1RD_0LA0RG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1RC_1LD0RF_---1LE_1RF1LD_0RA0LG_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_02 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RB0LD_1RE0LE_0RF1RG_1RG---_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_03 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RF0RD_0LE---_0LF0RF_0RG1LA_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12611_04 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LF1RD_0LA0RG_1LB1RF_1RF1RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_05 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RF0LD_1LA---_1LC1LG_1LC1RE_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LF0RD_1RA---_1RC1RG_1RC1LE_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_06 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA0RB_1LA0LA_0RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12611_07 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA0RG_1LA---_0RD0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12611_08 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RG_1RF---_1LG1LG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_09 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD1RG_1RE0LE_0RF1LB_1LG1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_10 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LB---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12611_11 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD---_0LE1RA_1RF0LB_0RG0RD_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_12 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_1RE0RG_0LG1LF_---0LA_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_13 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA0LG_0LC---_0RC0RF_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12611_14 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA1RE_0LC0LG_0RC0RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
