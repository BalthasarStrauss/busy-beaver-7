(* SBC7_2222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_2222_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_0RB0RG_0RF0RA_1RB1RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_2222_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_0RB0RG_0RF1LD_1RB1RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2222_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_1RB1RA_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2222_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LD_1RB1LF_0RD0RG_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RD_1LB1RF_0LD0LG_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2222_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LD_1RB1LF_0RD0RG_0LA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RD_1LB1RF_0LD0LG_0RA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_2222_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LF_1RB1RA_0RD0RG_1RD0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_2222_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LF_1RB1RA_0RD0RG_1RD0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2222_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LA0LF_0LE0RA_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RA0RF_0RE0LA_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2222_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LA0LF_0LE0RA_0LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RA0RF_0RE0LA_0RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2222_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LA0LF_0LE0RA_0LA1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RA0RF_0RE0LA_0RA1LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2222_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LA0LF_0LE0RA_0LA1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RA0RF_0RE0LA_0RA1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2222_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LA0LF_0LE0RA_0LA1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RA0RF_0RE0LA_0RA1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2222_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1RD1RA_0RF---_1RG0RA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2222_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RD_0RE0LC_0RF0LB_1RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2222_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RD_0RE0LC_0RF0LB_1RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
