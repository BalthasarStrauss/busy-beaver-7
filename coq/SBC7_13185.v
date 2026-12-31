(* SBC7_13185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13185_00 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1RC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1LC_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13185_01 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LB_1LB0RB_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RB_1RB0LB_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13185_02 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LG_1LB0RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RG_1RB0LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13185_03 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_1RC0RB_1LG1LF_0LB0RB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_1LC0LB_1RG1RF_0RB0LB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_13185_04 : ~halts (TM_from_str "1RB---_0LC1RC_1LF0RD_0RE1RB_1RC1RG_1LD0LB_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13185_05 : ~halts (TM_from_str "1RB---_0LC1RD_0LD1LC_1RA1RE_0LC1RF_0RD0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13185_06 : ~halts (TM_from_str "1RB---_0LC1RD_1RA1RD_1RE0RG_0LF0LF_0LC1LF_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13185_07 : ~halts (TM_from_str "1RB---_0LC1RE_1RD0LB_1RA1RB_1LC1RF_0RC0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_13185_08 : ~halts (TM_from_str "1RB---_0LC1RF_0RA0LD_1LE0RC_1RF0LB_0RG0RF_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D B [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=110010 d1=100010 d1a=- *)
Lemma sbc7_13185_09 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_1RD0RB_0LF0LB_0RG0RA_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [1;0;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13185_10 : ~halts (TM_from_str "1RB---_0LC1RF_1RD0RB_1LE0RC_0LF0LD_0LG0RD_1LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F F B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13185_11 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE0RB_1LB0RA_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13185_12 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE1LF_1LB0LF_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13185_13 : ~halts (TM_from_str "1RB---_0LC1RF_1RF0LD_0LE1RC_1LF1LB_1LG0RD_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1LF0RD_0RE1LC_1RF1RB_1RG0LD_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13185_14 : ~halts (TM_from_str "1RB---_0LC1RG_0RA1RD_0LE0RB_0LF1LE_1RA1RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
