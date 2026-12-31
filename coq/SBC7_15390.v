(* SBC7_15390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15390_00 : ~halts (TM_from_str "1RB1LC_0LA1LC_1LD0RD_0LE1RF_1LA1LB_0RC0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RC_1RD0LD_0RE1LF_1RA1RB_0LC0LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_15390_01 : ~halts (TM_from_str "1RB1LC_0LA1LC_1LD1RF_0LE0RG_1RA0RB_0RD0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15390_02 : ~halts (TM_from_str "1RB1LC_0LA1LD_0RB0LF_0LE0RC_1RF1LG_0RG---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RD_0LB0RF_0RE0LC_1LF1RG_0LG---_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_15390_03 : ~halts (TM_from_str "1RB1LC_0LA1LD_0RD0LF_---1RE_1RB1RG_1LB0RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_15390_04 : ~halts (TM_from_str "1RB1LC_0LA1LD_0RD0LF_---1RE_1RB1RG_1LB0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15390_05 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RD---_1LE0LB_1RF0RB_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15390_06 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LB_1RE1LF_0RF---_1LB0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0RB_1LE1RF_0LF---_1RB0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15390_07 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RG_1RE1LF_0RF---_1LB0RC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LG_1LE1RF_0LF---_1RB0LC_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15390_08 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RG_1RE1LF_0RF---_1LB0RC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LG_1LE1RF_0LF---_1RB0LC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15390_09 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD1LD_1LA0LB_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD1RD_1RA0RB_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15390_10 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD1RE_1RE1LF_0RF0LG_1LB0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD1LE_1LE1RF_0LF0RG_1RB0LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15390_11 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD1RG_1RE1LF_0RF---_1LB0RC_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD1LG_1LE1RF_0LF---_1RB0LC_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15390_12 : ~halts (TM_from_str "1RB1LC_0LA1LE_0RD---_1LF1RE_0RF0LG_0LG0RC_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15390_13 : ~halts (TM_from_str "1RB1LC_0LA1LE_0RD---_1LG0RE_0LF0RB_1RC1LD_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0LD---_1RG0LE_0RF0LB_1LC1RD_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011110 d1a=- *)
Lemma sbc7_15390_14 : ~halts (TM_from_str "1RB1LC_0LA1LE_0RD1LC_0RF1RE_1RD0LG_1LB0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [1] [0] [1;0;1] [0] [0;1;1;0;1;0] [0;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
