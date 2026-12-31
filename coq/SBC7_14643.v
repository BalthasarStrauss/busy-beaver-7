(* SBC7_14643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14643_00 : ~halts (TM_from_str "1RB0RC_1LA1LD_1LE0RB_0LG1RA_0LF1RB_1RG1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_1RE0LB_0RG1LA_0RF1LB_1LG1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14643_01 : ~halts (TM_from_str "1RB0RC_1LA1LD_1RF0LD_1LE0LA_1RF0LG_---0RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_1LF0RD_1RE0RA_1LF0RG_---0LG_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14643_02 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0LF_1LF0LA_0LB1RG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0RF_1RF0RA_0RB1LG_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14643_03 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0RF_1LF0LA_0LB0RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0LF_1RF0RA_0RB0LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14643_04 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0RF_1LF0LA_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0LF_1RF0RA_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14643_05 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0RF_1LF0LA_0LB1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0LF_1RF0RA_0RB1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14643_06 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0RG_1LF0LA_0LB0LF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0LG_1RF0RA_0RB0RF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14643_07 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0RG_1LF0LA_0LB0LF_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0LG_1RF0RA_0RB0RF_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14643_08 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0RG_1LF0LA_0LB0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0LG_1RF0RA_0RB0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14643_09 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0RG_1LF0LA_0LB0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0LG_1RF0RA_0RB0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14643_10 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE0RG_1LF0LA_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE0LG_1RF0RA_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14643_11 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE1LA_1LF0LA_0LB0RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE1RA_1RF0RA_0RB0LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14643_12 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE1LA_1LF0LA_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE1RA_1RF0RA_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14643_13 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE1RG_1LF0LA_0LB0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE1LG_1RF0RA_0RB0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14643_14 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0RE1RG_1LF0LA_0LB0LF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0LE1LG_1RF0RA_0RB0RF_0RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
