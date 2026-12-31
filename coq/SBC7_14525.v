(* SBC7_14525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14525_00 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD1LE_---1LE_1RA0LF_0LB0RE_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_0RD1RE_---1RE_1LA0RF_0RB0LE_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14525_01 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD1LE_---1LE_1RA0LF_0LB0RE_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_0RD1RE_---1RE_1LA0RF_0RB0LE_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14525_02 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD1RC_---1LE_1RA0LF_0LB0RE_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_0RD1LC_---1RE_1LA0RF_0RB0LE_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14525_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD1RC_---1LE_1RA0LF_0LB0RE_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_0RD1LC_---1RE_1LA0RF_0RB0LE_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14525_04 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RE_0LF0LE_0RA0LC_1RE1LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14525_05 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RE_1LE0LD_1RA0LF_0LD1RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14525_06 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RE_1LE0LD_1RA1LF_1RF0LD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14525_07 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RE_1LF0LE_0RA0LC_1RA0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14525_08 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RF_1RC0LE_1LD0LE_1RA1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14525_09 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RE_1RA0LC_1RF0LF_---1LG_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14525_10 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LF_1LE0LA_0LC0RC_0LB0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14525_11 : ~halts (TM_from_str "1RB0RA_1RC1LB_0LB0LD_1LA0RE_1RF1LC_---1RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14525_12 : ~halts (TM_from_str "1RB0RA_1RC1LB_0LB0LD_1RE0RD_---1RF_1RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14525_13 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB1RE_0RC1LD_---1RF_1RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14525_14 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD1RE_0RC1LD_---1RF_1RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
