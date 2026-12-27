(* BSIM7_10832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91783140115 ops=45522162 p=12 *)
Lemma bsim_10832_00 : halts (TM_from_str "1RB1LF_0RC1RA_0LD0RG_0LE0LA_1LA1LD_---0LG_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45522178). vm_cast_no_check (eq_refl (Some true)). Qed.
