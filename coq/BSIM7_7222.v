(* BSIM7_7222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38825745774 ops=21074984 p=12 *)
Lemma bsim_7222_00 : halts (TM_from_str "1RB1LD_1RC1LF_0LA1RD_1LA0LE_1RD0LF_0LG1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075000). vm_cast_no_check (eq_refl (Some true)). Qed.
