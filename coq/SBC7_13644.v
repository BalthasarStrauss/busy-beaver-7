(* SBC7_13644.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13644) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13644_00 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LG_0LE1RB_0RF1LC_0LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RG_0RE1LB_0LF1RC_0RA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13644_01 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1RC_1LE0RF_---1LF_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1LC_1RE0LF_---1RF_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13644_02 : ~halts (TM_from_str "1RB0LD_0RC0LA_1RD0RG_1RE0LE_0RF1LA_1LD1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13644_03 : ~halts (TM_from_str "1RB0LD_0RC0LB_0LD0RG_1LE0RB_1RC1LF_0RA1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13644_04 : ~halts (TM_from_str "1RB0LD_0RC0LB_0RD---_0RE0LF_1LF0RF_0LG1RA_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RB_0LD---_0LE0RF_1RF0LF_0RG1LA_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13644_05 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RD_1RE0RG_0RF1LF_0LA0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13644_06 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RD_1RE1RF_1LF0LA_0RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13644_07 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RD_1RE1RF_1LF1LD_0RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13644_08 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RD_1RE1RF_1LG0LA_0RG---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13644_09 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD0RF_1LE1LA_1RC1RA_1RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13644_10 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD1LD_0RE1RF_1LF1RA_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13644_11 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD1RA_0RE1LD_1LF1RF_0LA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13644_12 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD1RF_1LE1RG_1LA0LE_0RD---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RC_0RD1LF_1RE1LG_1RA0RE_0LD---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13644_13 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD1RF_1RE---_1LE0LF_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13644_14 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD1RG_0RE1RE_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
