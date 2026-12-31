(* SBC7_20257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20257_00 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20257_01 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20257_02 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0LF_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20257_03 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20257_04 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20257_05 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20257_06 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_20257_07 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD1RB_1LE0RA_0LB0RG_1LE0LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_20257_08 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD1RB_1LE0RA_0LB1RG_1LE0LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_20257_09 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD1RB_1LE0RA_0LB1RG_1LE0LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20257_10 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0LD_0LB0RA_1LB1RG_1LC---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0RD_0RB0LA_1RB1LG_1RC---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20257_11 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0LG_1LG0RA_1LB1RC_1LC---_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0RG_1RG0LA_1RB1LC_1RC---_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20257_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RF_1RD1LA_0LC0RB_0RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20257_13 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RF_1RD1LA_0LC0RB_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20257_14 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RF_1RD1LA_1LA0RB_0RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
