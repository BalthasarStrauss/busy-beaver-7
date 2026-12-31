(* SBC7_14957.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14957) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14957_00 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0LG_1RA0LE_1LC0RF_1RA---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0RG_1LA0RE_1RC0LF_1LA---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14957_01 : ~halts (TM_from_str "1RB0RE_1RC1RC_1RD0LF_1LE0RG_0RD1LB_1LC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14957_02 : ~halts (TM_from_str "1RB0RE_1RC1RD_0LB---_1LA1RG_0RD0LF_1LD---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14957_03 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD0LD_1LE1RF_0LB0RC_1RG---_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14957_04 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD1LA_1LE0LG_0LB0RF_0RD0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14957_05 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0LE_1RG0LE_0RA1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14957_06 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD---_0LA1RE_1LG1RF_0RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14957_07 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD---_1LA1RD_1RF0LF_1LG1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14957_08 : ~halts (TM_from_str "1RB0RE_1RC1RE_0RD0RG_1LE0RB_0LF0LD_1RB0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14957_09 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD---_0LA1RE_1LG1RF_0RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14957_10 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD0RA_1RF0LA_0LF---_1LG0RB_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14957_11 : ~halts (TM_from_str "1RB0RE_1RC1RE_1RD0LD_0RE0LG_1LF0RA_0LC0LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14957_12 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD0LB_1LE1RC_0LF0RG_0RA0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14957_13 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD0RA_1LE---_0LF0RC_0RA0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14957_14 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD0RA_1LE0RG_0LF0RC_0RA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
