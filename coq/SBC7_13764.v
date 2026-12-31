(* SBC7_13764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13764_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RE_1RG0LE_0RF0RA_1RG0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13764_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RE1RE_1LF---_1RE0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13764_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RE_1LA0LD_0RF1RG_0LA0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13764_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RE_1LA0LD_1RF1RG_0LE1LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13764_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RF_1LA1RE_0LA1LA_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13764_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RF_1RE0LD_0LE1LA_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011 d1=010 d1a=- *)
Lemma sbc7_13764_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RA_0LF1LE_0LB0LF_1LA0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LA_0RF1RE_0RB0RF_1RA0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [1] [0] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13764_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RA_0LF1LE_0LG0RF_1LA1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LA_0RF1RE_0RG0LF_1RA1RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13764_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RA_1LG1LE_0LB0LF_1LA1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LA_1RG1RE_0RB0RF_1RA1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13764_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RA_1LG1LE_0LB0LF_1LA1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LA_1RG1RE_0RB0RF_1RA1RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13764_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RA_1LG1LE_0LB0LF_1LA1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LA_1RG1RE_0RB0RF_1RA1RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13764_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RG_1LA1RE_1RF0LF_---1LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_13764_12 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RF_---0LE_1RA1LG_0LE0RF_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA1LF_---0RE_1LA1RG_0RE0LF_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13764_13 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD---_0LB0LE_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13764_14 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1LG_1LE0RA_0RE1LF_1LA---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1RG_1RE0LA_0LE1RF_1RA---_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
