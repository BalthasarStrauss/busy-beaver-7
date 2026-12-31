(* SBC7_19052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19052_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF1LD_0RE0LB_0LF0LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19052_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF1LD_0RE1LD_1RB0LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19052_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LG0LD_1LE---_0RB1RF_0RA0LG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19052_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LG0RD_0RB1RE_0LF---_0RC0LD_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19052_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RC0LD_1LE0LF_0LF1LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19052_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RC0LD_1LE1RB_0LF1LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19052_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_1LE1LC_0LF1RD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19052_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LA0LD_0LE---_1RD1LC_0RG0RB_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19052_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LC0LD_1LE1RB_0LF1RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19052_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LC0LD_1LE1RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19052_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0LE0LF_1RA---_1RG0LA_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_0RE0RF_1LA---_1LG0RA_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19052_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1LE1LG_0LF0RA_0RA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1RE1RG_0RF0LA_0LA0LE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19052_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_1LG0RB_0RG0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_19052_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_1LE1LG_1RF0LA_0LC1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_1RE1RG_1LF0RA_0RC1LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19052_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_1LE1LG_1RF0LA_1LA1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_1RE1RG_1LF0RA_1RA1LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.
