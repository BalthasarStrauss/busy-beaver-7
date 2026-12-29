(* SBC7_7792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7792_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RG---_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7792_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RF1RD_1LA0RE_0RB1RG_1RD0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_7792_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE0LB_1LA0RB_1RE0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD0RC_1LE0RB_1RA0LB_1LE0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7792_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7792_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7792_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7792_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7792_07 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7792_08 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RA_1RB0RE_1RG---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_7792_09 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE0LD_1LC---_0LF0LA_1RG0RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE0RD_1RC---_0RF0RA_1LG0LA_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_7792_10 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE0LD_1LC---_0LF0LA_1RG0RA_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE0RD_1RC---_0RF0RA_1LG0LA_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_7792_11 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE0LD_1LC---_0LF0LG_1RE0RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE0RD_1RC---_0RF0RG_1LE0LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_7792_12 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE0LD_1LC---_0LF0LG_1RE0RA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE0RD_1RC---_0RF0RG_1LE0LA_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_7792_13 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE0LD_1LC---_0LF0LG_1RE0RA_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE0RD_1RC---_0RF0RG_1LE0LA_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_7792_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE0LD_1LC---_0LF0LG_1RE0RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE0RD_1RC---_0RF0RG_1LE0LA_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
