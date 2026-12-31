(* SBC7_16937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16937_00 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1RG1LB_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1LG1RB_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16937_01 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA---_0RF0LC_0LC0RD_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16937_02 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LD_0RF0LB_1RC0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16937_03 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0LB_1RC0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16937_04 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LC_1RG0LE_0RA0RF_1LB0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16937_05 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1RC_1LE1LF_0RF0LD_0LB0RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16937_06 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16937_07 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RE1LD_0LE1LE_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1LE1RD_0RE1RE_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_16937_08 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RF0LD_1RE0RC_1LF---_0RA0LB_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1LF0RD_1LE0LC_1RF---_0LA0RB_0RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_16937_09 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1LB_0RA0RF_1LB0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_16937_10 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1LB_0RA0RF_1LC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_16937_11 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1LB_0RA0RF_1RC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16937_12 : ~halts (TM_from_str "1RB1RE_0LC1RB_0LD1RD_0LE0LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16937_13 : ~halts (TM_from_str "1RB1RE_0LC1RB_1RE1LD_1LE0RA_0RF1LG_1RB0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LB_1LE1RD_1RE0LA_0LF1RG_1LB0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_16937_14 : ~halts (TM_from_str "1RB1RE_0LC1RB_1RF0LD_1RE0RC_1LF---_0RA0LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LB_1LF0RD_1LE0LC_1RF---_0LA0RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.
