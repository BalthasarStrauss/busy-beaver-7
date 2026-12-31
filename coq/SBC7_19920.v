(* SBC7_19920.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19920) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19920_00 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB1LG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19920_01 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB1LG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19920_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB1LG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19920_03 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB1LG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19920_04 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_1RF0LG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19920_05 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_1RF0LG_0RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19920_06 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_1RF0LG_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_19920_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1RE0LG_1LA0LG_0LB---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19920_08 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB1LF_0LA0RE_0LC1RG_1RB1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RB1RF_0RA0LE_0RC1LG_1LB1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19920_09 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RE_1LB0LD_1RF---_0RA0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19920_10 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RG_1LE0RB_1RD1RA_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19920_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA0RF_0LB1LC_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA0LF_0RB1RC_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19920_12 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA0RF_0LB1LC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA0LF_0RB1RC_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19920_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA0RF_0LB1LC_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA0LF_0RB1RC_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19920_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA0RG_0LB1LC_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA0LG_0RB1RC_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
