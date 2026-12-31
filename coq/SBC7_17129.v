(* SBC7_17129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=110010 d1=100010 d1a=- *)
Lemma sbc7_17129_00 : ~halts (TM_from_str "1RB1RF_0LC0LE_0RA0RD_1RE---_0LF1RC_1LB1LG_1RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [1;0;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17129_01 : ~halts (TM_from_str "1RB1RF_0LC0LE_0RD0RB_1LA0RF_---1RF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17129_02 : ~halts (TM_from_str "1RB1RF_0LC0LE_0RD1RC_1LE1RA_0LA0RG_1LE---_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17129_03 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LE0RD_0LB---_0RA1LF_0RG0LG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RE_1RE0LD_0RB---_0LA1RF_0LG0RG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17129_04 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LE0RD_0LB0LG_0RA1LD_0RG0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RE_1RE0LD_0RB0RG_0LA1RD_0LG0RE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17129_05 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LE0RD_0LB0LG_0RA1LD_0RG1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RE_1RE0LD_0RB0RG_0LA1RD_0LG1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17129_06 : ~halts (TM_from_str "1RB1RF_0LC0LF_---1LD_1RE1RB_0RA1LB_0RG0LE_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17129_07 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LA1RD_0RE0LD_1LC1RA_1LC0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17129_08 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LE1LD_1LE---_1RF1LB_0RA0RG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RE1RD_1RE---_1LF1RB_0LA0LG_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17129_09 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LE1LD_1LE---_1RF1LB_0RG0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RE1RD_1RE---_1LF1RB_0LG0RE_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17129_10 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RD1RC_1LE1RA_0LA0RB_1LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17129_11 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RF0RD_0LE---_1RF0LB_0RG0RC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1101 d1a=- *)
Lemma sbc7_17129_12 : ~halts (TM_from_str "1RB1RF_0LC0LF_1LD1LC_1RE0RG_---0LA_0RA0RD_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_1RD1RC_1LE0LG_---0RA_0LA0LD_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17129_13 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE0LD_1RA1RC_1LB0RD_1RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17129_14 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE0RD_0RC---_1LA1RA_0LB1LG_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
