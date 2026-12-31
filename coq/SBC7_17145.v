(* SBC7_17145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17145_00 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RD0LD_1LA0LF_1RF1RE_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17145_01 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RF1RD_1LC1LB_0LD1LG_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RE_0LF1LD_1RC1RB_0RD1RG_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_02 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RG0LD_0LE---_1RF1LB_0RB1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RE_0LG0RD_0RE---_1LF1RB_0LB1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_17145_03 : ~halts (TM_from_str "1RB1RF_0LC1LE_1RF1LD_1LE0LF_0LB---_0RG1LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RE_1LF1RD_1RE0RF_0RB---_0LG1RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_04 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LA1RD_0RE0LD_1LC1RA_1LC0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_05 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LG0RD_0RE---_1LA1RF_0RC0LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_06 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LA1RD_0RE1LA_0LF0RG_1RG0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_07 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LA1RD_1RE0RB_0RC0LG_---0LD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_08 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LA1RD_1RE0RB_0RC0LG_0RE0LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_09 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LA1RD_1RE0RB_0RC1LG_---0LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_10 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LA1RD_1RE0RB_0RC1LG_---0LD_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17145_11 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LE1LD_1LE---_1RF1LG_1LC0RA_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RF_1RE1RD_1RE---_1LF1RG_1RC0LA_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17145_12 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LA1RD_0RE0LD_1LC1RA_1LC---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17145_13 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LB1LD_1LE0LB_1RA0RB_0RE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17145_14 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LC1LD_1LE0LB_1RA0RB_0RE0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
