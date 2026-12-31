(* SBC7_20073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20073_00 : ~halts (TM_from_str "1RB1RC_0LA0RA_0RD---_1LE1RG_0LF1RF_0RB0LG_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20073_01 : ~halts (TM_from_str "1RB1RC_0LA0RA_0RD0LB_1RE0LG_0RF1RA_1LG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20073_02 : ~halts (TM_from_str "1RB1RC_0LA0RA_0RD1LE_1LE1RG_0LF---_0RB0LG_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_20073_03 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD0LG_0RG1LE_0RF1LF_1RA0LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_20073_04 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0RF_0LE0RB_0LG1LF_1LD1RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20073_05 : ~halts (TM_from_str "1RB1RC_0LA0RC_0LD0RG_1RE0LE_0RF1LB_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20073_06 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20073_07 : ~halts (TM_from_str "1RB1RC_0LA0RC_1LD1RG_1LF0LE_1LF---_1RB0LC_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_1RD1LG_1RF0RE_1RF---_1LB0RC_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20073_08 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD---_1RF1LE_1RB0LF_1LG0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LD_0RD---_1LF1RE_1LB0RF_1RG0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20073_09 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD0LE_1LE1RF_1LA0LC_0RG---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20073_10 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LA1LD_1RF0LE_1LA0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20073_11 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LA1LD_1RF0LE_1LA0LE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20073_12 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LA1RD_0RE0LF_1LC0RA_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20073_13 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD0LA_1RF0LE_1LA0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20073_14 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD1LD_1RF0LE_1LA0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
