(* SBC7_13140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13140_00 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LA_0LE0LF_1LF1RC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RA_0RE0RF_1RF1LC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13140_01 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RF_0LE0LC_0RA0LC_1RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13140_02 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LB_0RG1RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13140_03 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1LG_0RE0LF_1LF0RF_0LC1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1RG_0LE0RF_1RF0LF_0RC1RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13140_04 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1RG_0RF0LG_1LC1LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13140_05 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13140_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_0LE0LC_0RA1LF_0RD0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_13140_07 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0LE0RF_1RA1LF_0LD0LB_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13140_08 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1RD_0RE1RB_0RF0LC_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13140_09 : ~halts (TM_from_str "1RB---_1LB0LC_0RD0LF_0LE1RD_1RF0RF_0RG0LA_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13140_10 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_0LE1RG_0RF0LD_1RC0RF_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13140_11 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LF_0RE0RG_0LF1RC_1RB0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13140_12 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1LC0LF_0RG1RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13140_13 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1LC0RD_0RG1LB_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13140_14 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1LC0RD_0RG1LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
