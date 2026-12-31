(* SBC7_19033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19033_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LE0LD_1LA1RB_1RB1LF_1LG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RE0RD_1RA1LB_1LB1RF_1RG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19033_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1LA---_1RF0LB_1LA1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19033_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LB_1RB0LB_0RD0RF_1RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19033_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LC_1RA0LF_0RD0LE_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD1RC_1LA0RF_0LD0RE_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_19033_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LC_1RA0LG_---1RF_1RA0LC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD1RC_1LA0RG_---1LF_1LA0RC_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_19033_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LC_1RB0LG_---1RF_1RA0LC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD1RC_1LB0RG_---1LF_1LA0RC_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_19033_06 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LC_1RB0LG_---1RF_1RA0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD1RC_1LB0RG_---1LF_1LA0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19033_07 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_0RB1LC_---1RA_1RA0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_0LB1RC_---1LA_1LA0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19033_08 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_1RA0LG_0LG0RF_1RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_1LA0RG_0RG0LF_1LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19033_09 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_1RA0LG_1RC0RF_1RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_1LA0RG_1LC0LF_1LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19033_10 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_1RB0LG_0LG0RF_1RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_1LB0RG_0RG0LF_1LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_19033_11 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_1RB0LG_1RC0RF_1RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_1LB0RG_1LC0LF_1LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19033_12 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_1RB1LC_---1RA_1RA0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_1LB1RC_---1LA_1LA0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19033_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_1RB1LC_---1RA_1RB0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_1LB1RC_---1LA_1LB0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19033_14 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LG_0LF1RC_1LB---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RG_0RF1LC_1RB---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.
