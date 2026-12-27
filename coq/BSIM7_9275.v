(* BSIM7_9275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=251561080534 ops=41604440 p=12 *)
Lemma bsim_9275_00 : halts (TM_from_str "1RB0LF_1LC1RD_0LE0LD_0RB0RE_1LA0LA_1RG1LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41604456). vm_cast_no_check (eq_refl (Some true)). Qed.
