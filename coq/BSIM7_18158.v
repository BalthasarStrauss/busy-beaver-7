(* BSIM7_18158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979384 ops=21075994 p=12 *)
Lemma bsim_18158_00 : halts (TM_from_str "1RB0RE_1LC---_1LA0LD_1RD0RE_1LF1RE_0LD1LG_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
