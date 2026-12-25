(* BSIM7_1274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176990278 ops=21075944 p=12 *)
Lemma bsim_1274_00 : halts (TM_from_str "1RB1LD_1LC1RB_0LF1LD_1LA0LE_0LG0LF_1RF0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075960). vm_cast_no_check (eq_refl (Some true)). Qed.
