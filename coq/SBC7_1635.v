(* SBC7_1635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1635_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD0LC_1RE1LA_0RD1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1635_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD0LC_1RE1LA_0RD1RB_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1635_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD0LC_1RE1LA_0RD1RB_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_1635_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD0LD_1LE0RE_0RA1RB_0RG---_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1635_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD1LD_0RA0LE_1RG1LA_1RG---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1635_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1635_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1635_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1635_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1635_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_1LB0LA_---0RF_0RG1RC_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE0RD_1RB0RA_---0LF_0LG1LC_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1635_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_1LB0LA_---0RF_0RG1RC_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE0RD_1RB0RA_---0LF_0LG1LC_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1635_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_1LC---_0RA0LF_1RG1LA_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1635_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_1LC0RB_0LB0RA_0RE0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1635_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_1LC0RB_0LB0RA_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1635_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_1LC0RB_0LB0RA_0RE0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
