(* SBC7_19863.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19863) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_19863_00 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RA_0LE---_1LG1LF_0RF0LC_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19863_01 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RA_0LE0RC_1LG1LF_0RG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19863_02 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD1RE_0LE0RE_1RF0RB_0LA1LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19863_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LB_1LE0RE_0LA0LE_1RF0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0RB_1RE0LE_0RA0RE_1LF0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_19863_04 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LD_1LE---_1RF0LD_0RB1LA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19863_05 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LD_0RE---_1LF1RA_0LA1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19863_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE---_1LF1LB_0LA1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19863_07 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE---_1LF1LG_0LA1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19863_08 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE---_1LF1RA_0LA1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19863_09 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE0LF_1LC---_0LA0LG_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19863_10 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE0LF_1LC---_0LA0LG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19863_11 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_1RE0LF_0LF---_0LA0LG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19863_12 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD---_1RE0RG_1LB1LD_0LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD---_1LE0LG_1RB1RD_0RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19863_13 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RD_1RE0RG_1LB---_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LD_1LE0LG_1RB---_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19863_14 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RD_1RE0RG_1LB---_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LD_1LE0LG_1RB---_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
