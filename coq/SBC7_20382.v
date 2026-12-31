(* SBC7_20382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_20382_00 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_1LE1RG_0LC1LB_0RA0LC_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LF0RD_1RE1LG_0RC1RB_0LA0RC_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20382_01 : ~halts (TM_from_str "1RB1RG_1LC---_1RF1LD_0LE0LD_1LC1LF_0RA0RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20382_02 : ~halts (TM_from_str "1RB1RG_1LC---_1RF1RD_1LC1LE_0RA0LD_1RG0RF_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20382_03 : ~halts (TM_from_str "1RB1RG_1LC---_1RF1RD_1LC1LE_0RA0LD_1RG0RF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_20382_04 : ~halts (TM_from_str "1RB1RG_1LC0LA_0LF0LD_0RE1LG_0LC---_1RA1LE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RA_0RF0RD_0LE1RG_0RC---_1LA1RE_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20382_05 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LA0RD_0RG1RE_1LF1RB_1LB0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RC_0RA0LD_0LG1LE_1RF1LB_1RB0RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20382_06 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RE1LD_0LB0LD_0RG0RF_0RA---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20382_07 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LB1RC_---1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20382_08 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RD0LB_0LA0RE_1RF0LD_0RD1LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20382_09 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20382_10 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RF1RD_0RA1LE_0LF1RB_1LD0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20382_11 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD1RC_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20382_12 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RD1RC_1LB1RF_0LA1LB_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20382_13 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE0LD_1LB0LB_0LC1RF_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE0RD_1RB0RB_0RC1LF_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20382_14 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0RD_1RB1LE_0LF0RC_1RA0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
