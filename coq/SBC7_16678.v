(* SBC7_16678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16678_00 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE0RA_0LF1LA_1RD0LG_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16678_01 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE0RA_0LF1LA_1RD0LG_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16678_02 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE0RA_0LF1LA_1RG0LG_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16678_03 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE0RA_0LF1LA_1RG0LG_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16678_04 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE1RA_0LE0LF_1LG0LB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16678_05 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD1LE_1LE0RA_0LF---_0RA1LG_1RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16678_06 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD---_0LE0RA_0RC1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_16678_07 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD---_1LE0RA_0RG0LF_0LG0LD_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16678_08 : ~halts (TM_from_str "1RB1RC_0LA1RC_0RD0LE_1LE0RB_0LF1RG_1RC1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LC_0LD0RE_1RE0LB_0RF1LG_1LC1RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16678_09 : ~halts (TM_from_str "1RB1RC_0LA1RC_0RD0RE_0LE0RA_1LF---_0LG1RC_1LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16678_10 : ~halts (TM_from_str "1RB1RC_0LA1RC_0RD1LG_1LE0RB_0LF0LC_0RB1LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LC_0LD1RG_1RE0LB_0RF0RC_0LB1RD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16678_11 : ~halts (TM_from_str "1RB1RC_0LA1RC_0RD1LG_1LE0RB_0LF0LC_1RB1LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LC_0LD1RG_1RE0LB_0RF0RC_1LB1RD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16678_12 : ~halts (TM_from_str "1RB1RC_0LA1RC_0RD1LG_1LE0RB_0LF0LC_1RC1LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LC_0LD1RG_1RE0LB_0RF0RC_1LC1RD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_16678_13 : ~halts (TM_from_str "1RB1RC_0LA1RC_1RD---_1LE0RA_0RG0LF_0LG0LD_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16678_14 : ~halts (TM_from_str "1RB1RC_0LA1RC_1RD0RG_0RE0LF_1LF---_0LG1LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
