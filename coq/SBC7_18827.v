(* SBC7_18827.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18827) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18827_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF1RG_0LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18827_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD0RG_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18827_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF0RG_1RB1LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18827_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18827_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18827_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1RA0LB_0RE0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18827_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1RA0LB_0RE0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18827_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1RA0LB_0RE1LF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18827_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1RA0LB_0RF0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18827_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1RA0LB_0RF0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18827_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1RA1LF_0RF0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18827_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LF_0LA0RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18827_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LF_0LA0RG_1LG---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18827_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LG_1LB0RF_0RA0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18827_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LB_0RF0LB_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
