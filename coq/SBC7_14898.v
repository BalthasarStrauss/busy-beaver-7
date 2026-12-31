(* SBC7_14898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14898_00 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD0LF_1LD0RE_1LF1RA_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD0RF_1RD0LE_1RF1LA_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14898_01 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD0LG_0RF0LE_1LG1RD_---1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD0RG_0LF0RE_1RG1LD_---1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14898_02 : ~halts (TM_from_str "1RB0RE_1LB1RC_0RA1RD_1LC1RE_0LF---_1RA0LG_1LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14898_03 : ~halts (TM_from_str "1RB0RE_1LB1RC_0RA1RD_1RE0LC_0LF---_1RA0LG_1LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14898_04 : ~halts (TM_from_str "1RB0RE_1LB1RC_0RA1RD_1RE1RE_0LF---_1RA0LG_1LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14898_05 : ~halts (TM_from_str "1RB0RE_1LB1RC_0RG0RD_1LE---_0LF1RC_0RA1LG_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14898_06 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA1LF_0RE0RC_1LG0LE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA1RF_0LE0LC_1RG0RE_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14898_07 : ~halts (TM_from_str "1RB0RE_1LC---_0LF1LD_1RA0LG_1RD0RC_1RD0RB_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14898_08 : ~halts (TM_from_str "1RB0RE_1LC---_0LF1LD_1RA0LG_1RD0RC_1RD0RB_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_14898_09 : ~halts (TM_from_str "1RB0RE_1LC---_0RF0LD_0LE1LG_1RC0LA_1RD1RB_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LF0RD_0RE1RG_1LC0RA_1LD1LB_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14898_10 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1LE1LA_0LF0LD_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LF1RD_1RE1RA_0RF0RD_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14898_11 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RA0LG_1LG0RC_0LE1LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LF1RD_1LA0RG_1RG0LC_0RE1RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14898_12 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RA0LG_1RD1RC_1LD0RG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14898_13 : ~halts (TM_from_str "1RB0RE_1LC---_0RG1LD_0LE1RA_1RF0LC_0RG0RD_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14898_14 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0LC_1RE0RG_0LA0RF_1RD0LE_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
