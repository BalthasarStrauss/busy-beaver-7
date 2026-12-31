(* SBC7_17092.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17092) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17092_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RF0LD_1LE---_1RB0LG_1LA1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1LF0RD_1RE---_1LB0RG_1RA1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17092_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1RE0LF_1RA0LB_1LE1LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17092_02 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1RE0LF_1RA0LB_1LE1LC_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17092_03 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1RE0LF_1RA0LB_1LE1LC_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17092_04 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1RE0LF_1RA0LB_1LE1RF_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17092_05 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1RE0LF_1RA0RG_1LE1LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_17092_06 : ~halts (TM_from_str "1RB1RE_1LC1RG_---1LD_1LE0RF_0LF0LC_0RG0LD_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_---1RD_1RE0LF_0RF0RC_0LG0RD_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_17092_07 : ~halts (TM_from_str "1RB1RE_1LC1RG_---1LD_1LE0RF_1LF0LB_1RB0LD_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_---1RD_1RE0LF_1RF0RB_1LB0RD_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_17092_08 : ~halts (TM_from_str "1RB1RE_1LC1RG_---1LD_1LE0RF_1LF0LC_1RB0LD_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_---1RD_1RE0LF_1RF0RC_1LB0RD_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17092_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0RD_1RG0LC_1RF0RB_1LF1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE0LD_1LG0RC_1LF0LB_1RF1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17092_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0LD_0LE---_1LC0RD_1RF0RB_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17092_11 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0RD_---0LE_1LF0RA_0RA0LB_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17092_12 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0RD_---0LE_1LF0RC_0RA0LB_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17092_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0RD_---0LE_1LF0RC_0RA0LB_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17092_14 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RA0LD_0LE1LA_1RF1LC_1RC1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
