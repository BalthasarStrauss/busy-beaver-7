(* SBC7_19272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19272_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_19272_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19272_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_0LB---_1LB1RE_1RA0LE_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19272_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LF_1LB0LF_1RC0LC_0LE0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19272_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LF_1LB0LF_1RG0LC_0LE0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19272_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RD_0RE0RA_1LF0RC_0LB1LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19272_06 : ~halts (TM_from_str "1RB0RG_1RC0LF_0LD0LG_1LB0RE_1RD1LC_0LA---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_0RD0RG_1RB0LE_1LD1RC_0RA---_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19272_07 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD---_0LE1RA_1RD1LB_1RE1LF_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19272_08 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD---_1LE1RG_0LB0RC_0RD1LE_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19272_09 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RA_0LE---_1LB0RC_0LE1LE_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19272_10 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RA_0LE---_1LB0RC_0LE1LG_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19272_11 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RA_0LE---_1LB0RE_0LE1LE_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19272_12 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19272_13 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19272_14 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RD_1LE1RA_1LB1LE_1RD0LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;0;1;0] 15000%N. Qed.
