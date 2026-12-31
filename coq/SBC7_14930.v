(* SBC7_14930.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14930) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14930_00 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LA0LD_0LE1RE_0RC1RF_1LC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14930_01 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LF1LD_0RE0LB_---0RF_1RA0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_1RF1RD_0LE0RB_---0LF_1LA0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_14930_02 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RE0LD_1LB1LC_0RA1RF_1LG0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_14930_03 : ~halts (TM_from_str "1RB0RE_1LC1RD_---0LD_1LA0LF_1LF1RA_0RG1LC_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_14930_04 : ~halts (TM_from_str "1RB0RE_1LC1RD_---0LD_1LA0LF_1RB1RA_0RG1LC_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14930_05 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LF0LD_1LA0LB_0RB1RA_0LG---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14930_06 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LG0LD_1LE0LB_0RB0RF_0LB1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14930_07 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LG0RB_0LA---_0RF1LC_1LC1RG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14930_08 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RA1LD_1RE---_0LG0LF_1LE0RF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_0LA1RD_1LE---_0RG0RF_1RE0LF_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E E A [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14930_09 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LF0LD_0LE0LB_0RB0RG_1LA---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14930_10 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LF0LD_0LE0LB_0RB0RG_1LA---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14930_11 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LF0LD_1LA0LB_0RB1RA_0LG---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14930_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1LA1RD_1RF0LB_1LC1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14930_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1LA1RD_1RF0LB_1RG1RG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_14930_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1RA0LG_0LA0RF_0LD0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1LA0RG_0RA0LF_0RD0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.
