(* BSIM7_11281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152766140989492 ops=46821721 p=8 *)
Lemma bsim_11281_00 : halts (TM_from_str "1RB0RG_1LC0RE_0LD1RD_0LE0RB_1RA0RF_1LC0LD_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
