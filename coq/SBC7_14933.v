(* SBC7_14933.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14933) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14933_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LC0LD_1LE1RB_0LF1RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF0LG_0RB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF0RG_0LB1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF1RB_0RB0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF1LB_0LB0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14933_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE1LB_1LF1RB_0RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE1RB_1RF1LB_0LE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14933_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LA_0RA0LA_0RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14933_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LA_0RA0LA_0RG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14933_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LA_0RA0LA_1LB0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB0RC_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB0RG_0RA0LD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB0RG_0RA1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB1RD_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB1RE_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB1RG_0RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB1RG_0RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14933_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RB1RG_0RA0LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
